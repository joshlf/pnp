/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Gennaro–Gertner–Katz–Trevisan (2005) Incompressible Permutation Core

This module formalizes the finite permutation-compression engine underlying the black-box
efficiency lower bounds of Rosario Gennaro and Luca Trevisan (*"Lower bounds on the efficiency of
generic cryptographic constructions"*, *FOCS 2000*, `doi:10.1109/SFCS.2000.892119`) and Rosario
Gennaro, Yael Gertner, Jonathan Katz, and Luca Trevisan (*"Lower bounds on the efficiency of
encryption and digital signature schemes"*, *STOC 2003*, `doi:10.1145/780542.780604`; full journal
version: *"Bounds on the Efficiency of Generic Cryptographic Constructions"*, *SIAM J. Comput.*
35(1):217–246, 2005, `doi:10.1137/S0097539704443276`).

## Mathematical Architecture

1. **Finite Adaptive Oracle Query Trees (`Section 1`):**
   An adaptive `q`-query oracle inverter `A : PermInverter N q` over `Fin N` maps each target image
   `y : Fin N` to a `PermQueryTree N q`. We establish exact query-set cardinality bounds
   (`querySet_card_le`) and agreement lemmas (`eval_congr_on_querySet`, `querySet_congr_on_querySet`)
   showing that evaluation depends solely on oracle values along the active query transcript.
2. **Mandatory Turán Self-Query Guard & Greedy Extraction (`Section 2`):**
   Given a permutation `π : Equiv.Perm (Fin N)` and an inverter `A`, we define the directed query
   relation `queryEdge A π x u := u ≠ x ∧ u ∈ (A (π x)).querySet π` strictly excluding self-loops
   (`u ≠ x`), and its symmetrized conflict graph `conflictAdj A π`. Excluding self-loops is
   mathematically load-bearing: if `A (π x)` queries `x` itself while trying to invert `y = π x`,
   the decoder immediately identifies `x` upon observing the first query that lands in the omitted
   domain set `I`. Without the `u ≠ x` guard, a self-verifying inverter creates a self-loop at every
   vertex and collapses every independent set to `∅` (witnessed explicitly in `Section 5`).
   We prove the exact Turán greedy independent-set bound `I₀.card ≤ (2 * q + 1) * I.card`
   (`turan_indep_set_extraction`) and lossless self-query-guarded decoding
   (`decodeTree_eq_self_of_indep`, `decodeInvOnImage_eq_symm`).
3. **Lossless Compression Cardinality & Exponential Bit-Saving (`Section 3`):**
   Any permutation `π ∈ Equiv.Perm (Fin N)` admitting an independent inverted set `I` of size `a`
   encodes injectively into `CompressedPermDesc N a` (recording `I`, `π(I)`, and the restricted
   bijection `Iᶜ ≃ π(I)ᶜ`) of cardinality `C(N, a)^2 * (N - a)!`, yielding the exact counting
   identity `card (CompressedPermDesc N a) * a! = C(N, a) * N!` and the unconditional bound
   `(highSuccessPerms A ((2 * q + 1) * a)).card * a! ≤ C(N, a) * N!`. Using the elementary factorial
   estimate `a ^ a ≤ 3 ^ a * a!`, we prove `C(N, a) * B ^ a ≤ a!` whenever `9 * B * N ≤ a ^ 2`,
   giving explicit `a`-bit compression `C(N, a) * 2 ^ a ≤ a!` for `18 * N ≤ a ^ 2`.
4. **Unconditional Existence of Incompressible Permutations (`Section 4`):**
   For any finite family `𝔽` of `q`-query inverters satisfying `𝔽.card * C(N, a) < a!` (in
   particular whenever `18 * N ≤ a ^ 2` and `𝔽.card < 2 ^ a`), there exists a permutation
   `π : Equiv.Perm (Fin N)` such that every `A ∈ 𝔽` inverts strictly fewer than `(2 * q + 1) * a`
   inputs (`exists_incompressible_perm_against_family`, `exists_incompressible_perm_of_bits`).
5. **Choice-Free `decide` Witnesses & Self-Query Sharpness (`Section 5`):**
   Concrete kernel-checked `decide` witnesses verify `C(16, 8) < 8!`, `C(64, 18) < 18!`, lossless
   finite permutation compression/decoding round-trip on `Fin 4`, and the Turán self-query sharpness
   separation showing why the `u ≠ x` guard is strictly necessary.

## Scope Boundary
All theorems in this module are finite, unconditional combinatorial counting theorems over
`Equiv.Perm (Fin N)`. They establish black-box oracle query–success lower bounds against random
permutations and make no claims about unrelativized `P ≠ NP` or non-black-box constructions.
-/

set_option autoImplicit false

namespace PNP.GGKT05IncompressiblePermutationCore

open scoped BigOperators

/-! ## Section 1: Finite Adaptive Oracle Query Trees -/

/-- Adaptive decision tree making at most `q` queries to an oracle `Fin N → Fin N` before
outputting a guess in `Fin N`. Early halting is permitted via `done` at any remaining budget `q`. -/
inductive PermQueryTree (N : ℕ) : ℕ → Type where
  -- Halt without further queries and output `guess`.
  | done {q : ℕ} (guess : Fin N) : PermQueryTree N q
  -- Query the oracle at `ask` and branch adaptively on the response.
  | query {q : ℕ} (ask : Fin N) (next : Fin N → PermQueryTree N q) : PermQueryTree N (q + 1)

/-- Evaluate an adaptive query tree `t` with oracle `f : Fin N → Fin N`. -/
def PermQueryTree.eval {N q : ℕ} (f : Fin N → Fin N) : PermQueryTree N q → Fin N
  | .done g => g
  | .query ask next => (next (f ask)).eval f

/-- Ordered list of oracle inputs queried by `t` when run with oracle `f`. -/
def PermQueryTree.queryList {N q : ℕ} (f : Fin N → Fin N) : PermQueryTree N q → List (Fin N)
  | .done _ => []
  | .query ask next => ask :: (next (f ask)).queryList f

/-- Finite set of oracle inputs queried by `t` when run with oracle `f`. -/
def PermQueryTree.querySet {N q : ℕ} (f : Fin N → Fin N) : PermQueryTree N q → Finset (Fin N)
  | .done _ => ∅
  | .query ask next => insert ask ((next (f ask)).querySet f)

/-- Ordered list of oracle responses observed by `t` when run with oracle `f`. -/
def PermQueryTree.answerList {N q : ℕ} (f : Fin N → Fin N) : PermQueryTree N q → List (Fin N)
  | .done _ => []
  | .query ask next => f ask :: (next (f ask)).answerList f

/-- The query list of a budget-`q` tree has length at most `q`. -/
theorem PermQueryTree.queryList_length_le {N q : ℕ} (f : Fin N → Fin N)
    (t : PermQueryTree N q) : (t.queryList f).length ≤ q := by
  induction t with
  | done _ => simp [PermQueryTree.queryList]
  | query ask next ih =>
      simp only [PermQueryTree.queryList, List.length_cons]
      exact Nat.succ_le_succ (ih (f ask))

/-- The answer list of a budget-`q` tree has length equal to the query list length. -/
theorem PermQueryTree.answerList_length_eq {N q : ℕ} (f : Fin N → Fin N)
    (t : PermQueryTree N q) : (t.answerList f).length = (t.queryList f).length := by
  induction t with
  | done _ => rfl
  | query ask next ih =>
      simp [PermQueryTree.answerList, PermQueryTree.queryList, ih]

/-- Membership in `querySet` coincides with membership in `queryList`. -/
theorem PermQueryTree.mem_querySet_iff_mem_queryList {N q : ℕ} (f : Fin N → Fin N)
    (t : PermQueryTree N q) (u : Fin N) :
    u ∈ t.querySet f ↔ u ∈ t.queryList f := by
  induction t with
  | done _ => simp [PermQueryTree.querySet, PermQueryTree.queryList]
  | query ask next ih =>
      simp [PermQueryTree.querySet, PermQueryTree.queryList, ih (f ask)]

/-- A budget-`q` adaptive query tree makes at most `q` distinct oracle queries. -/
theorem PermQueryTree.querySet_card_le {N q : ℕ} (f : Fin N → Fin N)
    (t : PermQueryTree N q) : (t.querySet f).card ≤ q := by
  induction t with
  | done _ => simp [PermQueryTree.querySet]
  | query ask next ih =>
      simp only [PermQueryTree.querySet]
      exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (ih (f ask)))

/-- If two oracles agree on every input queried by `t` under `f₁`, then `t` outputs the same value,
makes the same query sequence, and queries the same finite set under `f₂`. -/
theorem PermQueryTree.eval_and_trace_congr {N q : ℕ} {f₁ f₂ : Fin N → Fin N}
    (t : PermQueryTree N q) (h : ∀ u ∈ t.querySet f₁, f₂ u = f₁ u) :
    t.eval f₂ = t.eval f₁ ∧ t.querySet f₂ = t.querySet f₁ ∧ t.queryList f₂ = t.queryList f₁ := by
  induction t with
  | done g => simp [PermQueryTree.eval, PermQueryTree.querySet, PermQueryTree.queryList]
  | query ask next ih =>
      have hask : f₂ ask = f₁ ask := h ask (by simp [PermQueryTree.querySet])
      have hsub : ∀ u ∈ (next (f₁ ask)).querySet f₁, f₂ u = f₁ u :=
        fun u hu => h u (by simp [PermQueryTree.querySet, hu])
      have hrec := ih (f₁ ask) hsub
      refine ⟨?_, ?_, ?_⟩
      · simp [PermQueryTree.eval, hask, hrec.1]
      · simp [PermQueryTree.querySet, hask, hrec.2.1]
      · simp [PermQueryTree.queryList, hask, hrec.2.2]

/-- Agreement of `eval` whenever two oracles coincide on `t.querySet f₁`. -/
theorem PermQueryTree.eval_congr_on_querySet {N q : ℕ} {f₁ f₂ : Fin N → Fin N}
    (t : PermQueryTree N q) (h : ∀ u ∈ t.querySet f₁, f₂ u = f₁ u) :
    t.eval f₂ = t.eval f₁ :=
  (t.eval_and_trace_congr h).1

/-- Agreement of `querySet` whenever two oracles coincide on `t.querySet f₁`. -/
theorem PermQueryTree.querySet_congr_on_querySet {N q : ℕ} {f₁ f₂ : Fin N → Fin N}
    (t : PermQueryTree N q) (h : ∀ u ∈ t.querySet f₁, f₂ u = f₁ u) :
    t.querySet f₂ = t.querySet f₁ :=
  (t.eval_and_trace_congr h).2.1

/-- An adaptive `q`-query oracle inverter on `Fin N`, assigning a `q`-query tree to each image `y`. -/
abbrev PermInverter (N q : ℕ) := Fin N → PermQueryTree N q

/-- The finite set of domain inputs `x : Fin N` on which inverter `A` recovers `x` from `π x`. -/
def invertedSet {N q : ℕ} (A : PermInverter N q) (π : Equiv.Perm (Fin N)) : Finset (Fin N) :=
  Finset.univ.filter (fun x => (A (π x)).eval π = x)

/-- Characterization of membership in `invertedSet`. -/
theorem mem_invertedSet_iff {N q : ℕ} (A : PermInverter N q) (π : Equiv.Perm (Fin N))
    (x : Fin N) : x ∈ invertedSet A π ↔ (A (π x)).eval π = x := by
  simp [invertedSet]

/-! ## Section 2: Mandatory Turán Self-Query Guard & Greedy Independent-Set Extraction -/

/-- Directed query-conflict edge with the **mandatory self-query guard `u ≠ x`**: there is a
directed edge `x → u` iff `u ≠ x` and `A (π x)` queries `u` under oracle `π`. Excluding self-loops
is essential so that self-checking inverters (`x ∈ querySet π (A (π x))`) remain compressible. -/
def queryEdge {N q : ℕ} (A : PermInverter N q) (π : Equiv.Perm (Fin N)) (x u : Fin N) : Prop :=
  u ≠ x ∧ u ∈ (A (π x)).querySet π

/-- Decidability of `queryEdge`. -/
instance instDecidableQueryEdge {N q : ℕ} (A : PermInverter N q) (π : Equiv.Perm (Fin N))
    (x u : Fin N) : Decidable (queryEdge A π x u) :=
  inferInstanceAs (Decidable (u ≠ x ∧ u ∈ (A (π x)).querySet π))

/-- Symmetrized simple query-conflict graph: `x` and `u` conflict iff `x → u` or `u → x` under the
strict `u ≠ x` self-query guard. -/
def conflictAdj {N q : ℕ} (A : PermInverter N q) (π : Equiv.Perm (Fin N)) (x u : Fin N) : Prop :=
  queryEdge A π x u ∨ queryEdge A π u x

/-- Decidability of `conflictAdj`. -/
instance instDecidableConflictAdj {N q : ℕ} (A : PermInverter N q) (π : Equiv.Perm (Fin N))
    (x u : Fin N) : Decidable (conflictAdj A π x u) :=
  inferInstanceAs (Decidable (queryEdge A π x u ∨ queryEdge A π u x))

/-- The conflict graph has no self-loops (immediate consequence of the `u ≠ x` self-query guard). -/
theorem conflictAdj_irrefl {N q : ℕ} (A : PermInverter N q) (π : Equiv.Perm (Fin N))
    (x : Fin N) : ¬ conflictAdj A π x x := by
  rintro (⟨hne, _⟩ | ⟨hne, _⟩) <;> exact hne rfl

/-- The conflict graph is symmetric. -/
theorem conflictAdj_symm {N q : ℕ} (A : PermInverter N q) (π : Equiv.Perm (Fin N))
    {x u : Fin N} : conflictAdj A π x u ↔ conflictAdj A π u x :=
  Or.comm

/-- A subset `I ⊆ Fin N` is conflict-independent for `(A, π)` if no two elements of `I` share a
guarded conflict edge. -/
def IsConflictIndep {N q : ℕ} (A : PermInverter N q) (π : Equiv.Perm (Fin N))
    (I : Finset (Fin N)) : Prop :=
  ∀ x ∈ I, ∀ u ∈ I, ¬ conflictAdj A π x u

/-- Decidability of `IsConflictIndep`. -/
instance instDecidableIsConflictIndep {N q : ℕ} (A : PermInverter N q) (π : Equiv.Perm (Fin N))
    (I : Finset (Fin N)) : Decidable (IsConflictIndep A π I) :=
  inferInstanceAs (Decidable (∀ x ∈ I, ∀ u ∈ I, ¬ conflictAdj A π x u))

/-- Every subset of a conflict-independent set is conflict-independent. -/
theorem IsConflictIndep.subset {N q : ℕ} {A : PermInverter N q} {π : Equiv.Perm (Fin N)}
    {I J : Finset (Fin N)} (hI : IsConflictIndep A π I) (hJI : J ⊆ I) :
    IsConflictIndep A π J :=
  fun x hx u hu => hI x (hJI hx) u (hJI hu)

/-- Out-neighborhood of `x` inside `S` under the directed `queryEdge` relation. -/
private def outNbrs {N q : ℕ} (A : PermInverter N q) (π : Equiv.Perm (Fin N))
    (S : Finset (Fin N)) (x : Fin N) : Finset (Fin N) :=
  S.filter (fun u => queryEdge A π x u)

/-- In-neighborhood of `x` inside `S` under the directed `queryEdge` relation. -/
private def inNbrs {N q : ℕ} (A : PermInverter N q) (π : Equiv.Perm (Fin N))
    (S : Finset (Fin N)) (x : Fin N) : Finset (Fin N) :=
  S.filter (fun u => queryEdge A π u x)

/-- Undirected conflict neighborhood of `x` inside `S`. -/
private def conflictNbrs {N q : ℕ} (A : PermInverter N q) (π : Equiv.Perm (Fin N))
    (S : Finset (Fin N)) (x : Fin N) : Finset (Fin N) :=
  S.filter (fun u => conflictAdj A π x u)

private theorem outNbrs_card_le {N q : ℕ} (A : PermInverter N q) (π : Equiv.Perm (Fin N))
    (S : Finset (Fin N)) (x : Fin N) : (outNbrs A π S x).card ≤ q := by
  have hsub : outNbrs A π S x ⊆ (A (π x)).querySet π := by
    intro u hu
    unfold outNbrs at hu
    exact (Finset.mem_filter.mp hu).2.2
  exact le_trans (Finset.card_le_card hsub) ((A (π x)).querySet_card_le π)

private theorem conflictNbrs_card_le_add {N q : ℕ} (A : PermInverter N q) (π : Equiv.Perm (Fin N))
    (S : Finset (Fin N)) (x : Fin N) :
    (conflictNbrs A π S x).card ≤ (outNbrs A π S x).card + (inNbrs A π S x).card := by
  have hsub : conflictNbrs A π S x ⊆ outNbrs A π S x ∪ inNbrs A π S x := by
    intro u hu
    unfold conflictNbrs at hu
    have hmem := Finset.mem_filter.mp hu
    rcases hmem.2 with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmem.1, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmem.1, h2⟩)
  exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

private theorem sum_inNbrs_eq_sum_outNbrs {N q : ℕ} (A : PermInverter N q) (π : Equiv.Perm (Fin N))
    (S : Finset (Fin N)) :
    ∑ x ∈ S, (inNbrs A π S x).card = ∑ x ∈ S, (outNbrs A π S x).card := by
  have h1 : ∀ x ∈ S, (inNbrs A π S x).card = ∑ u ∈ S, if queryEdge A π u x then 1 else 0 := by
    intro x _
    rw [inNbrs, Finset.card_filter]
  have h2 : ∀ u ∈ S, (outNbrs A π S u).card = ∑ x ∈ S, if queryEdge A π u x then 1 else 0 := by
    intro u _
    rw [outNbrs, Finset.card_filter]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_comm]

private theorem sum_conflictNbrs_le {N q : ℕ} (A : PermInverter N q) (π : Equiv.Perm (Fin N))
    (S : Finset (Fin N)) :
    ∑ x ∈ S, (conflictNbrs A π S x).card ≤ 2 * q * S.card := by
  have hstep : ∑ x ∈ S, (conflictNbrs A π S x).card ≤
      ∑ x ∈ S, ((outNbrs A π S x).card + (inNbrs A π S x).card) :=
    Finset.sum_le_sum (fun x _ => conflictNbrs_card_le_add A π S x)
  rw [Finset.sum_add_distrib, sum_inNbrs_eq_sum_outNbrs, ← two_mul] at hstep
  have hout : ∑ x ∈ S, (outNbrs A π S x).card ≤ S.card * q := by
    calc ∑ x ∈ S, (outNbrs A π S x).card
      _ ≤ ∑ _x ∈ S, q := Finset.sum_le_sum (fun x _ => outNbrs_card_le A π S x)
      _ = S.card * q := Finset.sum_const_nat (fun _ _ => rfl)
  calc ∑ x ∈ S, (conflictNbrs A π S x).card
    _ ≤ 2 * ∑ x ∈ S, (outNbrs A π S x).card := hstep
    _ ≤ 2 * (S.card * q) := Nat.mul_le_mul_left 2 hout
    _ = 2 * q * S.card := by ring

private theorem exists_low_degree_vertex {N q : ℕ} (A : PermInverter N q) (π : Equiv.Perm (Fin N))
    {S : Finset (Fin N)} (hS : S.Nonempty) :
    ∃ v ∈ S, (conflictNbrs A π S v).card ≤ 2 * q := by
  by_contra hall
  push Not at hall
  have hge : S.card * (2 * q + 1) ≤ ∑ x ∈ S, (conflictNbrs A π S x).card := by
    calc S.card * (2 * q + 1)
      _ = ∑ _x ∈ S, (2 * q + 1) := (Finset.sum_const_nat (fun _ _ => rfl)).symm
      _ ≤ ∑ x ∈ S, (conflictNbrs A π S x).card := Finset.sum_le_sum (fun x hx => hall x hx)
  have hle := sum_conflictNbrs_le A π S
  have hpos : 0 < S.card := Finset.card_pos.mpr hS
  have hlt : 2 * q * S.card < S.card * (2 * q + 1) := by
    rw [Nat.mul_comm S.card (2 * q + 1), Nat.add_mul, Nat.one_mul]
    omega
  omega

/-- **Turán Greedy Independent-Set Extraction Bound (`turan_indep_set_extraction`):**
Every finite subset `I₀ ⊆ Fin N` contains a conflict-independent subset `I ⊆ I₀` (under the
self-query-guarded conflict graph `conflictAdj A π`) satisfying `I₀.card ≤ (2 * q + 1) * I.card`. -/
theorem turan_indep_set_extraction {N q : ℕ} (A : PermInverter N q) (π : Equiv.Perm (Fin N))
    (I₀ : Finset (Fin N)) :
    ∃ I : Finset (Fin N), I ⊆ I₀ ∧ IsConflictIndep A π I ∧ I₀.card ≤ (2 * q + 1) * I.card := by
  classical
  induction hcard : I₀.card using Nat.strong_induction_on generalizing I₀ with
  | h k ih =>
      by_cases hne : I₀.Nonempty
      · obtain ⟨v, hv, hdeg⟩ := exists_low_degree_vertex A π hne
        let S' : Finset (Fin N) := I₀.filter (fun u => u ≠ v ∧ ¬ conflictAdj A π v u)
        have hS'_sub : S' ⊆ I₀ := Finset.filter_subset _ _
        have hv_not_S' : v ∉ S' := by simp [S']
        have hS'_lt : S'.card < k := by
          rw [← hcard]
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hS'_sub, fun heq =>
            hv_not_S' (heq ▸ hv)⟩)
        obtain ⟨I', hI'_sub, hI'_indep, hI'_card⟩ := ih S'.card hS'_lt S' rfl
        have hv_not_I' : v ∉ I' := fun h => hv_not_S' (hI'_sub h)
        refine ⟨insert v I', Finset.insert_subset hv (hI'_sub.trans hS'_sub), ?_, ?_⟩
        · intro x hx u hu
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · rcases Finset.mem_insert.mp hu with rfl | hu'
            · exact conflictAdj_irrefl A π _
            · exact (Finset.mem_filter.mp (hI'_sub hu')).2.2
          · rcases Finset.mem_insert.mp hu with rfl | hu'
            · intro hc
              exact (Finset.mem_filter.mp (hI'_sub hx')).2.2 ((conflictAdj_symm A π).mp hc)
            · exact hI'_indep x hx' u hu'
        · have hcover : I₀ ⊆ insert v (S' ∪ conflictNbrs A π I₀ v) := by
            intro u hu
            by_cases huv : u = v
            · simp [huv]
            · by_cases hc : conflictAdj A π v u
              · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
                  (Finset.mem_filter.mpr ⟨hu, hc⟩))
              · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
                  (Finset.mem_filter.mpr ⟨hu, huv, hc⟩))
          have hI₀_le : I₀.card ≤ 1 + S'.card + (conflictNbrs A π I₀ v).card := by
            calc I₀.card
              _ ≤ (insert v (S' ∪ conflictNbrs A π I₀ v)).card := Finset.card_le_card hcover
              _ ≤ (S' ∪ conflictNbrs A π I₀ v).card + 1 := Finset.card_insert_le _ _
              _ ≤ (S'.card + (conflictNbrs A π I₀ v).card) + 1 :=
                    Nat.add_le_add_right (Finset.card_union_le _ _) 1
              _ = 1 + S'.card + (conflictNbrs A π I₀ v).card := by omega
          rw [Finset.card_insert_of_notMem hv_not_I', Nat.mul_add, Nat.mul_one]
          omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        subst hne
        exact ⟨∅, Finset.Subset.refl _, fun _ h => absurd h (Finset.notMem_empty _),
          by simp [← hcard]⟩

/-- Integer-division form of the Turán independent-set extraction bound:
`|I₀| / (2 * q + 1) ≤ |I|`. -/
theorem turan_indep_set_div_bound {N q : ℕ} (A : PermInverter N q) (π : Equiv.Perm (Fin N))
    (I₀ : Finset (Fin N)) :
    ∃ I : Finset (Fin N), I ⊆ I₀ ∧ IsConflictIndep A π I ∧ I₀.card / (2 * q + 1) ≤ I.card := by
  obtain ⟨I, hsub, hind, hmul⟩ := turan_indep_set_extraction A π I₀
  refine ⟨I, hsub, hind, ?_⟩
  exact Nat.div_le_of_le_mul (by simpa [Nat.mul_comm] using hmul)

/-- Trimming a conflict-independent set to an exact target cardinality `a ≤ I.card`. -/
theorem exists_indep_subset_of_card {N q a : ℕ} {A : PermInverter N q} {π : Equiv.Perm (Fin N)}
    {I : Finset (Fin N)} (hind : IsConflictIndep A π I) (ha : a ≤ I.card) :
    ∃ I' : Finset (Fin N), I' ⊆ I ∧ I'.card = a ∧ IsConflictIndep A π I' := by
  obtain ⟨I', hsub, hcard⟩ := Finset.exists_subset_card_eq ha
  exact ⟨I', hsub, hcard, hind.subset hsub⟩

/-- Self-query-guarded permutation decoder on a single query tree `t`: whenever `t` queries an
element `ask ∈ I`, it immediately returns `ask` as the recovered preimage (valid because the
`u ≠ x` conflict guard guarantees no other element of `I` can be queried along `A (π x)`).
Queries outside `I` are answered directly from the explicit table `π_out`. -/
def decodeTree {N q : ℕ} (I : Finset (Fin N)) (π_out : ∀ x : Fin N, x ∉ I → Fin N) :
    PermQueryTree N q → Fin N
  | .done g => g
  | .query ask next =>
      if h : ask ∈ I then ask else decodeTree I π_out (next (π_out ask h))

private theorem decodeTree_eq_of_guarded {N q : ℕ} (I : Finset (Fin N))
    (π : Equiv.Perm (Fin N)) (π_out : ∀ x : Fin N, x ∉ I → Fin N)
    (hout : ∀ u (hu : u ∉ I), π_out u hu = π u) (x : Fin N)
    (t : PermQueryTree N q)
    (hguard : ∀ u ∈ t.querySet π, u ∈ I → u = x)
    (heval : t.eval π = x) :
    decodeTree I π_out t = x := by
  induction t with
  | done g => exact heval
  | query ask next ih =>
      simp only [decodeTree]
      by_cases h : ask ∈ I
      · simp only [h, ↓reduceDIte]
        exact hguard ask (by simp [PermQueryTree.querySet]) h
      · simp only [h, ↓reduceDIte, hout ask h]
        apply ih (π ask)
        · intro u hu huI
          exact hguard u (by simp [PermQueryTree.querySet, hu]) huI
        · exact heval

/-- **Lossless Self-Query-Guarded Decoding Theorem (`decodeTree_eq_self_of_indep`):**
If `I ⊆ invertedSet A π` is conflict-independent under `conflictAdj A π` (with the `u ≠ x`
self-query guard) and `π_out` matches `π` outside `I`, then `decodeTree I π_out (A (π x)) = x`
for every `x ∈ I`—whether or not `A (π x)` queries `x` itself. -/
theorem decodeTree_eq_self_of_indep {N q : ℕ} {A : PermInverter N q} {π : Equiv.Perm (Fin N)}
    {I : Finset (Fin N)} (hsub : I ⊆ invertedSet A π) (hind : IsConflictIndep A π I)
    (π_out : ∀ x : Fin N, x ∉ I → Fin N) (hout : ∀ u (hu : u ∉ I), π_out u hu = π u)
    {x : Fin N} (hx : x ∈ I) :
    decodeTree I π_out (A (π x)) = x := by
  apply decodeTree_eq_of_guarded I π π_out hout x (A (π x))
  · intro u hu huI
    by_contra hne
    exact hind x hx u huI (Or.inl ⟨hne, hu⟩)
  · exact (mem_invertedSet_iff A π x).mp (hsub hx)

/-! ## Section 3: Lossless Permutation Compression & Binomial–Factorial Bit-Saving -/

/-- A compressed description of a permutation `π ∈ Equiv.Perm (Fin N)` relative to a fixed inverter:
the omitted domain set `I` of cardinality `a`, its image set `J = π(I)` of cardinality `a`, and the
explicit bijection `rest : Iᶜ ≃ Jᶜ` specifying `π` on all non-omitted inputs. -/
abbrev CompressedPermDesc (N a : ℕ) :=
  Σ (I : {s : Finset (Fin N) // s.card = a}) (J : {s : Finset (Fin N) // s.card = a}),
    ({x : Fin N // x ∉ I.1} ≃ {y : Fin N // y ∉ J.1})

/-- Reconstruct the inverse permutation `π⁻¹` on all of `Fin N` from a fixed inverter `A` and a
compressed description `d : CompressedPermDesc N a`. -/
def decodeInvFromDesc {N q a : ℕ} (A : PermInverter N q) (d : CompressedPermDesc N a)
    (y : Fin N) : Fin N :=
  let I := d.1.1
  let J := d.2.1.1
  let rest := d.2.2
  if hy : y ∈ J then
    decodeTree I (fun x hx => (rest ⟨x, hx⟩).1) (A y)
  else
    (rest.symm ⟨y, hy⟩).1

/-- Build the compressed description of `π` induced by an omitted domain set `I` of size `a`. -/
def encodePermWithSet {N a : ℕ} (π : Equiv.Perm (Fin N)) (I : Finset (Fin N)) (hcard : I.card = a) :
    CompressedPermDesc N a :=
  let J : Finset (Fin N) := I.image π
  have hJcard : J.card = a := by
    rw [Finset.card_image_of_injective _ π.injective, hcard]
  let rest : {x : Fin N // x ∉ I} ≃ {y : Fin N // y ∉ J} :=
    { toFun := fun x => ⟨π x.1, by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨x', hx', hpx⟩
        exact x.2 (π.injective hpx ▸ hx')⟩
      invFun := fun y => ⟨π.symm y.1, by
        intro hmem
        exact y.2 (Finset.mem_image.mpr ⟨π.symm y.1, hmem, π.apply_symm_apply y.1⟩)⟩
      left_inv := fun x => Subtype.ext (π.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (π.apply_symm_apply y.1) }
  ⟨⟨I, hcard⟩, ⟨J, hJcard⟩, rest⟩

/-- **Exact Lossless Round-Trip Theorem (`decodeInvFromDesc_encodePermWithSet`):**
Whenever `I ⊆ invertedSet A π` is conflict-independent of cardinality `a`, decoding
`encodePermWithSet π I hcard` recovers `π.symm y` identically for every `y : Fin N`. -/
theorem decodeInvFromDesc_encodePermWithSet {N q a : ℕ} (A : PermInverter N q)
    (π : Equiv.Perm (Fin N)) (I : Finset (Fin N)) (hcard : I.card = a)
    (hsub : I ⊆ invertedSet A π) (hind : IsConflictIndep A π I) (y : Fin N) :
    decodeInvFromDesc A (encodePermWithSet π I hcard) y = π.symm y := by
  dsimp only [decodeInvFromDesc, encodePermWithSet]
  by_cases hy : y ∈ I.image π
  · simp only [hy, ↓reduceDIte]
    rcases Finset.mem_image.mp hy with ⟨x, hxI, rfl⟩
    rw [π.symm_apply_apply]
    exact decodeTree_eq_self_of_indep hsub hind (fun u _ => π u) (fun _ _ => rfl) hxI
  · simp only [hy, ↓reduceDIte]
    rfl

/-- Distinct permutations cannot share the same compressed description whenever both encodings arise
from valid conflict-independent inverted sets. -/
theorem encodePermWithSet_eq_imp_perm_eq {N q a : ℕ} {A : PermInverter N q}
    {π₁ π₂ : Equiv.Perm (Fin N)} {I₁ I₂ : Finset (Fin N)}
    (hc₁ : I₁.card = a) (hc₂ : I₂.card = a)
    (hs₁ : I₁ ⊆ invertedSet A π₁) (hs₂ : I₂ ⊆ invertedSet A π₂)
    (hi₁ : IsConflictIndep A π₁ I₁) (hi₂ : IsConflictIndep A π₂ I₂)
    (heq : encodePermWithSet π₁ I₁ hc₁ = encodePermWithSet π₂ I₂ hc₂) :
    π₁ = π₂ := by
  apply Equiv.symm_bijective.injective
  apply Equiv.ext
  intro y
  have h1 := decodeInvFromDesc_encodePermWithSet A π₁ I₁ hc₁ hs₁ hi₁ y
  have h2 := decodeInvFromDesc_encodePermWithSet A π₂ I₂ hc₂ hs₂ hi₂ y
  rw [heq] at h1
  exact h1.symm.trans h2

/-- The cardinality of `a`-element subsets of `Fin N` equals `Nat.choose N a`. -/
theorem card_finset_card_eq (N a : ℕ) :
    Fintype.card {s : Finset (Fin N) // s.card = a} = Nat.choose N a := by
  have hcard := Finset.card_powersetCard a (Finset.univ : Finset (Fin N))
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  rw [← hcard, ← Fintype.card_coe]
  refine Fintype.card_of_bijective (f := fun s : {s : Finset (Fin N) // s.card = a} =>
    (⟨s.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.2⟩⟩ :
      {s : Finset (Fin N) // s ∈ (Finset.univ : Finset (Fin N)).powersetCard a})) ⟨?_, ?_⟩
  · intro x y hxy
    exact Subtype.ext (Subtype.mk.inj hxy)
  · intro y
    exact ⟨⟨y.1, (Finset.mem_powersetCard.mp y.2).2⟩, Subtype.ext rfl⟩

/-- Exact cardinality of `CompressedPermDesc N a`: `C(N, a) * C(N, a) * (N - a)!`. -/
theorem card_compressedPermDesc (N a : ℕ) :
    Fintype.card (CompressedPermDesc N a) =
      Nat.choose N a * Nat.choose N a * Nat.factorial (N - a) := by
  have hfiber : ∀ (I J : {s : Finset (Fin N) // s.card = a}),
      Fintype.card ({x : Fin N // x ∉ I.1} ≃ {y : Fin N // y ∉ J.1}) = Nat.factorial (N - a) := by
    intro I J
    have hIc : Fintype.card {x : Fin N // x ∉ I.1} = N - a := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, I.2]
    have hJc : Fintype.card {y : Fin N // y ∉ J.1} = N - a := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, J.2]
    have heq : {x : Fin N // x ∉ I.1} ≃ {y : Fin N // y ∉ J.1} :=
      Fintype.equivOfCardEq (hIc.trans hJc.symm)
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) heq.symm),
      Fintype.card_perm, hIc]
  rw [Fintype.card_sigma]
  simp_rw [Fintype.card_sigma, hfiber]
  simp only [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_univ, card_finset_card_eq]
  ring

/-- Exact binomial–factorial compression identity:
`card (CompressedPermDesc N a) * a! = C(N, a) * N!` for every `a ≤ N`. -/
theorem card_compressedPermDesc_mul_factorial {N a : ℕ} (ha : a ≤ N) :
    Fintype.card (CompressedPermDesc N a) * Nat.factorial a =
      Nat.choose N a * Nat.factorial N := by
  rw [card_compressedPermDesc]
  have hcho := Nat.choose_mul_factorial_mul_factorial ha
  calc Nat.choose N a * Nat.choose N a * Nat.factorial (N - a) * Nat.factorial a
    _ = Nat.choose N a * (Nat.choose N a * Nat.factorial a * Nat.factorial (N - a)) := by ring
    _ = Nat.choose N a * Nat.factorial N := by rw [hcho]

/-- The set of permutations admitting an `a`-element conflict-independent inverted set for `A`. -/
noncomputable def compressiblePerms {N q : ℕ} (A : PermInverter N q) (a : ℕ) :
    Finset (Equiv.Perm (Fin N)) :=
  by
    classical
    exact Finset.univ.filter (fun π =>
      ∃ I : Finset (Fin N), I.card = a ∧ I ⊆ invertedSet A π ∧ IsConflictIndep A π I)

/-- The set of permutations on which inverter `A` succeeds on at least `m` inputs. -/
def highSuccessPerms {N q : ℕ} (A : PermInverter N q) (m : ℕ) :
    Finset (Equiv.Perm (Fin N)) :=
  Finset.univ.filter (fun π => m ≤ (invertedSet A π).card)

/-- Any permutation on which `A` succeeds on at least `(2 * q + 1) * a` inputs is `a`-compressible
via Turán independent-set extraction. -/
theorem highSuccessPerms_subset_compressible {N q a m : ℕ} (A : PermInverter N q)
    (hm : (2 * q + 1) * a ≤ m) :
    highSuccessPerms A m ⊆ compressiblePerms A a := by
  classical
  intro π hπ
  simp only [highSuccessPerms, Finset.mem_filter, Finset.mem_univ, true_and] at hπ
  simp only [compressiblePerms, Finset.mem_filter, Finset.mem_univ, true_and]
  obtain ⟨I, hsub, hind, hmul⟩ := turan_indep_set_extraction A π (invertedSet A π)
  have ha_le : a ≤ I.card := by
    have hle : (2 * q + 1) * a ≤ (2 * q + 1) * I.card := le_trans hm (le_trans hπ hmul)
    exact Nat.le_of_mul_le_mul_left hle (Nat.succ_pos (2 * q))
  obtain ⟨I', hI'sub, hI'card, hI'ind⟩ := exists_indep_subset_of_card hind ha_le
  exact ⟨I', hI'card, hI'sub.trans hsub, hI'ind⟩

/-- **Exact Compression Cardinality Bound (`compressiblePerms_card_le`):**
The number of `a`-compressible permutations for a fixed `q`-query inverter `A` is at most
`Fintype.card (CompressedPermDesc N a)`. -/
theorem compressiblePerms_card_le {N q a : ℕ} (A : PermInverter N q) :
    (compressiblePerms A a).card ≤ Fintype.card (CompressedPermDesc N a) := by
  classical
  have hex : ∀ π : {p : Equiv.Perm (Fin N) // p ∈ compressiblePerms A a},
      ∃ I : Finset (Fin N), I.card = a ∧ I ⊆ invertedSet A π.1 ∧ IsConflictIndep A π.1 I := by
    intro π
    have hmem := π.2
    simp only [compressiblePerms, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact hmem
  choose fI hfI_card hfI_sub hfI_ind using hex
  let enc : {p : Equiv.Perm (Fin N) // p ∈ compressiblePerms A a} → CompressedPermDesc N a :=
    fun π => encodePermWithSet π.1 (fI π) (hfI_card π)
  have hinj : Function.Injective enc := by
    intro π₁ π₂ heq
    exact Subtype.ext (encodePermWithSet_eq_imp_perm_eq (hfI_card π₁) (hfI_card π₂)
      (hfI_sub π₁) (hfI_sub π₂) (hfI_ind π₁) (hfI_ind π₂) heq)
  simpa [Fintype.card_coe] using Fintype.card_le_of_injective enc hinj

/-- **Lossless Single-Inverter Query–Success Compression Bound
(`highSuccessPerms_card_mul_factorial_le`):**
For every `q`-query inverter `A` and every `a ≤ N`, the fraction of all `N!` permutations on which
`A` succeeds on at least `(2 * q + 1) * a` inputs is at most `C(N, a) / a!`, expressed integrally
as `(highSuccessPerms A ((2 * q + 1) * a)).card * a! ≤ C(N, a) * N!`. -/
theorem highSuccessPerms_card_mul_factorial_le {N q a : ℕ} (A : PermInverter N q) (ha : a ≤ N) :
    (highSuccessPerms A ((2 * q + 1) * a)).card * Nat.factorial a ≤
      Nat.choose N a * Nat.factorial N := by
  have h1 : (highSuccessPerms A ((2 * q + 1) * a)).card ≤
      Fintype.card (CompressedPermDesc N a) :=
    le_trans (Finset.card_le_card (highSuccessPerms_subset_compressible A le_rfl))
      (compressiblePerms_card_le A)
  calc (highSuccessPerms A ((2 * q + 1) * a)).card * Nat.factorial a
    _ ≤ Fintype.card (CompressedPermDesc N a) * Nat.factorial a :=
          Nat.mul_le_mul_right _ h1
    _ = Nat.choose N a * Nat.factorial N :=
          card_compressedPermDesc_mul_factorial ha

/-! ### Elementary Factorial Lower Bound & Exponential Bit-Saving Estimates -/

private theorem two_pow_pred_le_factorial (k : ℕ) : 2 ^ (k - 1) ≤ Nat.factorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
      cases k with
      | zero => simp
      | succ m =>
          simp only [Nat.add_sub_cancel, Nat.factorial_succ, pow_succ]
          have h2 : 2 ≤ m + 1 + 1 := by omega
          calc 2 ^ m * 2 = 2 * 2 ^ m := Nat.mul_comm _ _
            _ ≤ (m + 1 + 1) * Nat.factorial (m + 1) := Nat.mul_le_mul h2 ih

private theorem choose_mul_factorial_le_pow (n k : ℕ) :
    Nat.choose n k * Nat.factorial k ≤ n ^ k := by
  rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.descFactorial_le_pow n k

private theorem succ_pow_le_three_mul_pow (a : ℕ) (ha : 1 ≤ a) :
    (a + 1) ^ a ≤ 3 * a ^ a := by
  have hrat : (((a + 1) ^ a : ℕ) : ℚ) ≤ 3 * ((a ^ a : ℕ) : ℚ) := by
    have ha_pos : (0 : ℚ) < (a : ℚ) := by exact_mod_cast ha
    have ha_pow_pos : (0 : ℚ) < (a : ℚ) ^ a := pow_pos ha_pos a
    have hbin : (((a + 1) ^ a : ℕ) : ℚ) =
        ∑ k ∈ Finset.range (a + 1), (Nat.choose a k : ℚ) * (a : ℚ) ^ (a - k) := by
      have hnat : (a + 1) ^ a = ∑ k ∈ Finset.range (a + 1), Nat.choose a k * a ^ (a - k) := by
        have h := add_pow 1 a a
        rw [Nat.add_comm 1 a] at h
        rw [h]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [Nat.mul_comm]
      exact_mod_cast hnat
    rw [hbin]
    have hterm : ∀ k ∈ Finset.range (a + 1),
        (Nat.choose a k : ℚ) * (a : ℚ) ^ (a - k) ≤
          (if k = 0 then (1 : ℚ) else ((1 / 2 : ℚ) ^ (k - 1))) * (a : ℚ) ^ a := by
      intro k hk
      have hk_le : k ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      by_cases hk0 : k = 0
      · subst hk0; simp
      · simp only [hk0, ↓reduceIte]
        have hcf_nat : Nat.choose a k * 2 ^ (k - 1) ≤ a ^ k :=
          le_trans (Nat.mul_le_mul_left _ (two_pow_pred_le_factorial k))
            (choose_mul_factorial_le_pow a k)
        have hcf : (Nat.choose a k : ℚ) * (2 : ℚ) ^ (k - 1) ≤ (a : ℚ) ^ k := by
          exact_mod_cast hcf_nat
        have h2pos : (0 : ℚ) < (2 : ℚ) ^ (k - 1) := by positivity
        have hdiv : (Nat.choose a k : ℚ) ≤ (1 / 2 : ℚ) ^ (k - 1) * (a : ℚ) ^ k := by
          rw [one_div, inv_pow, ← div_eq_inv_mul, le_div_iff₀ h2pos]
          exact hcf
        have hpow_eq : (a : ℚ) ^ k * (a : ℚ) ^ (a - k) = (a : ℚ) ^ a := by
          rw [← pow_add, Nat.add_sub_of_le hk_le]
        calc (Nat.choose a k : ℚ) * (a : ℚ) ^ (a - k)
          _ ≤ ((1 / 2 : ℚ) ^ (k - 1) * (a : ℚ) ^ k) * (a : ℚ) ^ (a - k) :=
                mul_le_mul_of_nonneg_right hdiv (by positivity)
          _ = (1 / 2 : ℚ) ^ (k - 1) * (a : ℚ) ^ a := by rw [mul_assoc, hpow_eq]
    have hsum_le := Finset.sum_le_sum hterm
    rw [← Finset.sum_mul] at hsum_le
    have hgeom : ∑ k ∈ Finset.range (a + 1),
        (if k = 0 then (1 : ℚ) else (1 / 2 : ℚ) ^ (k - 1)) ≤ 3 := by
      rw [Finset.sum_range_succ']
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have htail : ∀ m : ℕ, ∑ i ∈ Finset.range m, (1 / 2 : ℚ) ^ i = 2 - 2 * (1 / 2 : ℚ) ^ m := by
        intro m
        induction m with
        | zero => norm_num
        | succ m ihm =>
            rw [Finset.sum_range_succ, ihm, pow_succ]
            ring
      rw [htail a]
      have hnn : (0 : ℚ) ≤ 2 * (1 / 2 : ℚ) ^ a := by positivity
      linarith
    calc ∑ k ∈ Finset.range (a + 1), (Nat.choose a k : ℚ) * (a : ℚ) ^ (a - k)
      _ ≤ (∑ k ∈ Finset.range (a + 1),
            (if k = 0 then (1 : ℚ) else (1 / 2 : ℚ) ^ (k - 1))) * (a : ℚ) ^ a := hsum_le
      _ ≤ 3 * (a : ℚ) ^ a := mul_le_mul_of_nonneg_right hgeom (le_of_lt ha_pow_pos)
      _ = 3 * ((a ^ a : ℕ) : ℚ) := by push_cast; rfl
  exact_mod_cast hrat

/-- Elementary Stirling-type lower bound on factorials: `a ^ a ≤ 3 ^ a * a!` for every `a : ℕ`. -/
theorem pow_le_three_pow_mul_factorial (a : ℕ) : a ^ a ≤ 3 ^ a * Nat.factorial a := by
  induction a with
  | zero => simp
  | succ a ih =>
      cases a with
      | zero => simp
      | succ m =>
          have hstep := succ_pow_le_three_mul_pow (m + 1) (Nat.succ_pos m)
          rw [pow_succ, pow_succ, Nat.factorial_succ]
          calc (m + 1 + 1) ^ (m + 1) * (m + 1 + 1)
            _ ≤ (3 * (m + 1) ^ (m + 1)) * (m + 1 + 1) := Nat.mul_le_mul_right _ hstep
            _ ≤ (3 * (3 ^ (m + 1) * Nat.factorial (m + 1))) * (m + 1 + 1) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 ih)
            _ = 3 ^ (m + 1) * 3 * ((m + 1 + 1) * Nat.factorial (m + 1)) := by ring

/-- **Master Binomial–Factorial Compression Inequality (`choose_mul_pow_le_factorial`):**
Whenever `9 * B * N ≤ a ^ 2` (with `1 ≤ N`), we obtain exact multiplicative compression
`C(N, a) * B ^ a ≤ a!` (saving at least `a * log₂ B` bits relative to raw `log₂(N!)` encoding). -/
theorem choose_mul_pow_le_factorial {N a B : ℕ} (hN : 1 ≤ N)
    (hsq : 9 * B * N ≤ a ^ 2) :
    Nat.choose N a * B ^ a ≤ Nat.factorial a := by
  have h1 : a ^ (2 * a) ≤ 9 ^ a * (Nat.factorial a) ^ 2 := by
    have hpow := Nat.pow_le_pow_left (pow_le_three_pow_mul_factorial a) 2
    rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm a 2] at hpow
    have h9 : 3 ^ (2 * a) = 9 ^ a := by
      rw [pow_mul]
      norm_num
    rwa [h9] at hpow
  have h2 : Nat.choose N a * a ^ (2 * a) ≤ (9 * N) ^ a * Nat.factorial a := by
    calc Nat.choose N a * a ^ (2 * a)
      _ ≤ Nat.choose N a * (9 ^ a * (Nat.factorial a) ^ 2) := Nat.mul_le_mul_left _ h1
      _ = (Nat.choose N a * Nat.factorial a) * (9 ^ a * Nat.factorial a) := by ring
      _ ≤ N ^ a * (9 ^ a * Nat.factorial a) :=
            Nat.mul_le_mul_right _ (choose_mul_factorial_le_pow N a)
      _ = (9 * N) ^ a * Nat.factorial a := by rw [mul_pow]; ring
  have h3 : (9 * N) ^ a * B ^ a ≤ a ^ (2 * a) := by
    have hpow : (9 * B * N) ^ a ≤ a ^ (2 * a) := by
      have hp := Nat.pow_le_pow_left hsq a
      rwa [← pow_mul] at hp
    calc (9 * N) ^ a * B ^ a = (9 * B * N) ^ a := by rw [← mul_pow]; ring_nf
      _ ≤ a ^ (2 * a) := hpow
  have hpos : 0 < (9 * N) ^ a := Nat.pow_pos (by omega)
  have h4 : (9 * N) ^ a * (Nat.choose N a * B ^ a) ≤ (9 * N) ^ a * Nat.factorial a := by
    calc (9 * N) ^ a * (Nat.choose N a * B ^ a)
      _ = Nat.choose N a * ((9 * N) ^ a * B ^ a) := by ring
      _ ≤ Nat.choose N a * a ^ (2 * a) := Nat.mul_le_mul_left _ h3
      _ ≤ (9 * N) ^ a * Nat.factorial a := h2
  exact Nat.le_of_mul_le_mul_left h4 hpos

/-- Explicit `a`-bit compression threshold (`B = 2`): whenever `18 * N ≤ a ^ 2` (with `1 ≤ N`),
`C(N, a) * 2 ^ a ≤ a!`, certifying a compression gain of at least `a` full bits. -/
theorem choose_mul_two_pow_le_factorial {N a : ℕ} (hN : 1 ≤ N) (hsq : 18 * N ≤ a ^ 2) :
    Nat.choose N a * 2 ^ a ≤ Nat.factorial a :=
  choose_mul_pow_le_factorial hN (by omega)

/-- Strict inequality `C(N, a) < a!` whenever `1 ≤ N`, `1 ≤ a`, and `18 * N ≤ a ^ 2`. -/
theorem choose_lt_factorial_of_sq {N a : ℕ} (hN : 1 ≤ N) (ha : 1 ≤ a) (hsq : 18 * N ≤ a ^ 2) :
    Nat.choose N a < Nat.factorial a := by
  have h2a : 2 ≤ 2 ^ a := by
    calc 2 = 2 ^ 1 := by simp
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) ha
  have hle := choose_mul_two_pow_le_factorial hN hsq
  by_cases hch : Nat.choose N a = 0
  · rw [hch]; exact Nat.factorial_pos a
  · have hch_pos : 1 ≤ Nat.choose N a := Nat.pos_of_ne_zero hch
    have hlt : Nat.choose N a < Nat.choose N a * 2 ^ a := by
      calc Nat.choose N a = Nat.choose N a * 1 := (Nat.mul_one _).symm
        _ < Nat.choose N a * 2 := Nat.mul_lt_mul_of_pos_left (by omega) hch_pos
        _ ≤ Nat.choose N a * 2 ^ a := Nat.mul_le_mul_left _ h2a
    exact lt_of_lt_of_le hlt hle

/-! ## Section 4: Unconditional Existence of Incompressible Permutations -/

/-- **Unconditional Incompressible Permutation Existence (`exists_incompressible_perm_against_family`):**
Given any finite family `𝔽` of `q`-query oracle inverters over `Fin N` and parameter `a ≤ N`
satisfying `𝔽.card * C(N, a) < a!`, there exists a permutation `π : Equiv.Perm (Fin N)` such that
EVERY inverter `A ∈ 𝔽` succeeds on strictly fewer than `(2 * q + 1) * a` inputs. -/
theorem exists_incompressible_perm_against_family {N q a : ℕ}
    (𝔽 : Finset (PermInverter N q)) (ha : a ≤ N)
    (hbeat : 𝔽.card * Nat.choose N a < Nat.factorial a) :
    ∃ π : Equiv.Perm (Fin N), ∀ A ∈ 𝔽, (invertedSet A π).card < (2 * q + 1) * a := by
  classical
  let bad : Finset (Equiv.Perm (Fin N)) := 𝔽.biUnion (fun A => highSuccessPerms A ((2 * q + 1) * a))
  have hbad_mul : bad.card * Nat.factorial a < Nat.factorial a * Nat.factorial N := by
    have hu : bad.card ≤ ∑ A ∈ 𝔽, (highSuccessPerms A ((2 * q + 1) * a)).card :=
      Finset.card_biUnion_le
    calc bad.card * Nat.factorial a
      _ ≤ (∑ A ∈ 𝔽, (highSuccessPerms A ((2 * q + 1) * a)).card) * Nat.factorial a :=
            Nat.mul_le_mul_right _ hu
      _ = ∑ A ∈ 𝔽, (highSuccessPerms A ((2 * q + 1) * a)).card * Nat.factorial a :=
            Finset.sum_mul _ _ _
      _ ≤ ∑ _A ∈ 𝔽, (Nat.choose N a * Nat.factorial N) :=
            Finset.sum_le_sum (fun A _ => highSuccessPerms_card_mul_factorial_le A ha)
      _ = 𝔽.card * (Nat.choose N a * Nat.factorial N) :=
            Finset.sum_const_nat (fun _ _ => rfl)
      _ = (𝔽.card * Nat.choose N a) * Nat.factorial N := by ring
      _ < Nat.factorial a * Nat.factorial N :=
            Nat.mul_lt_mul_of_pos_right hbeat (Nat.factorial_pos N)
  have hbad_lt : bad.card < Fintype.card (Equiv.Perm (Fin N)) := by
    rw [Fintype.card_perm, Fintype.card_fin]
    have hlt : bad.card * Nat.factorial a < Nat.factorial N * Nat.factorial a := by
      simpa [Nat.mul_comm] using hbad_mul
    exact Nat.lt_of_mul_lt_mul_right hlt
  have hne : (Finset.univ \ bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset (Equiv.Perm (Fin N))) ⊆ bad :=
      Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ] at hle
    omega
  obtain ⟨π, hπ⟩ := hne
  have hnot_bad : π ∉ bad := (Finset.mem_sdiff.mp hπ).2
  refine ⟨π, fun A hA => ?_⟩
  by_contra hge
  push Not at hge
  have hmem : π ∈ highSuccessPerms A ((2 * q + 1) * a) := by
    simp [highSuccessPerms, hge]
  exact hnot_bad (Finset.mem_biUnion.mpr ⟨A, hA, hmem⟩)

/-- **Exponential-Family Incompressibility Theorem (`exists_incompressible_perm_of_bits`):**
Whenever `1 ≤ N`, `18 * N ≤ a ^ 2`, `a ≤ N`, and `𝔽.card < 2 ^ a`, there exists a permutation
`π : Equiv.Perm (Fin N)` defeating every `q`-query inverter `A ∈ 𝔽` beyond `(2 * q + 1) * a - 1`
inverted inputs. For `N = 2 ^ n` and `a = 5 * 2 ^ (n / 2)`, this defeats any family of `< 2 ^ a`
non-uniform circuits simultaneously. -/
theorem exists_incompressible_perm_of_bits {N q a : ℕ}
    (𝔽 : Finset (PermInverter N q)) (hN : 1 ≤ N) (ha : a ≤ N)
    (hsq : 18 * N ≤ a ^ 2) (hcard : 𝔽.card < 2 ^ a) :
    ∃ π : Equiv.Perm (Fin N), ∀ A ∈ 𝔽, (invertedSet A π).card < (2 * q + 1) * a := by
  apply exists_incompressible_perm_against_family 𝔽 ha
  by_cases hch : Nat.choose N a = 0
  · rw [hch, Nat.mul_zero]; exact Nat.factorial_pos a
  · have hch_pos : 0 < Nat.choose N a := Nat.pos_of_ne_zero hch
    calc 𝔽.card * Nat.choose N a
      _ < 2 ^ a * Nat.choose N a := Nat.mul_lt_mul_of_pos_right hcard hch_pos
      _ = Nat.choose N a * 2 ^ a := Nat.mul_comm _ _
      _ ≤ Nat.factorial a := choose_mul_two_pow_le_factorial hN hsq

/-- Explicit single-inverter query–success trade-off: for a permutation `π` incompressible against
`{A}` at threshold `(2 * q + 1) * a`, achieving at least `m` inversions forces
`m < (2 * q + 1) * a`, i.e., `q ≥ (m / a - 1) / 2` in exact integral form `m < (2 * q + 1) * a`. -/
theorem query_success_tradeoff_of_incompressible {N q a m : ℕ}
    (A : PermInverter N q) (π : Equiv.Perm (Fin N))
    (hincomp : (invertedSet A π).card < (2 * q + 1) * a)
    (hsucc : m ≤ (invertedSet A π).card) :
    m < (2 * q + 1) * a :=
  lt_of_le_of_lt hsucc hincomp

/-! ## Section 5: Choice-Free `decide` Finite Witnesses & Turán Self-Query Sharpness -/

/-- Choice-free `decide` witness: `C(16, 8) = 12870 < 40320 = 8!`. -/
theorem witness_choose_16_8_lt_fact : Nat.choose 16 8 < Nat.factorial 8 := by decide

/-- Choice-free `decide` witness: `3 * C(16, 8) = 38610 < 40320 = 8!`, showing three `q`-query
inverters simultaneously fail to cover `S_16` at independent-set size `a = 8`. -/
theorem witness_choose_16_8_three_inverters : 3 * Nat.choose 16 8 < Nat.factorial 8 := by decide

/-- Choice-free `decide` witness: `C(64, 18) < 18!`. -/
theorem witness_choose_64_18_lt_fact : Nat.choose 64 18 < Nat.factorial 18 := by decide

/-- Concrete 4-cycle permutation `0 ↦ 1 ↦ 2 ↦ 3 ↦ 0` on `Fin 4` used in finite round-trip and
self-query sharpness witnesses. -/
def witnessPerm4 : Equiv.Perm (Fin 4) where
  toFun
    | ⟨0, _⟩ => ⟨1, by decide⟩
    | ⟨1, _⟩ => ⟨2, by decide⟩
    | ⟨2, _⟩ => ⟨3, by decide⟩
    | ⟨3, _⟩ => ⟨0, by decide⟩
  invFun
    | ⟨0, _⟩ => ⟨3, by decide⟩
    | ⟨1, _⟩ => ⟨0, by decide⟩
    | ⟨2, _⟩ => ⟨1, by decide⟩
    | ⟨3, _⟩ => ⟨2, by decide⟩
  left_inv := by
    rintro ⟨x, hx⟩
    match x, hx with
    | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  right_inv := by
    rintro ⟨x, hx⟩
    match x, hx with
    | 0, _ | 1, _ | 2, _ | 3, _ => rfl

/-- Concrete `1`-query inverter on `Fin 4`: on target `y = 2`, it queries `0` (outside `I = {1, 3}`)
and outputs `1` iff the answer is `1`; on `y = 0`, it outputs `3` directly; on other targets it
outputs `0`. -/
def witnessInv4 : PermInverter 4 1
  | ⟨2, _⟩ => .query ⟨0, by decide⟩ (fun r => if r = ⟨1, by decide⟩ then .done ⟨1, by decide⟩
      else .done ⟨0, by decide⟩)
  | ⟨0, _⟩ => .done ⟨3, by decide⟩
  | _ => .done ⟨0, by decide⟩

/-- The omitted domain set `I = {1, 3} ⊆ Fin 4` for the lossless round-trip witness. -/
def witnessIndepSet4 : Finset (Fin 4) := {⟨1, by decide⟩, ⟨3, by decide⟩}

/-- Kernel-checked finite `decide` witness verifying that `I = {1, 3}` has cardinality `2`, lies in
`invertedSet witnessInv4 witnessPerm4`, and is conflict-independent. -/
theorem witness_roundtrip_indep4 :
    witnessIndepSet4.card = 2 ∧
    witnessIndepSet4 ⊆ invertedSet witnessInv4 witnessPerm4 ∧
    IsConflictIndep witnessInv4 witnessPerm4 witnessIndepSet4 := by
  decide

/-- Kernel-checked finite `decide` witness verifying exact lossless round-trip decoding of
`witnessPerm4` on every `y : Fin 4` from its compressed description omitting `I = {1, 3}`. -/
theorem witness_lossless_roundtrip4 :
    ∀ y : Fin 4,
      decodeInvFromDesc witnessInv4
        (encodePermWithSet (a := 2) witnessPerm4 witnessIndepSet4 (by decide)) y =
      witnessPerm4.symm y := by
  decide

/-- **Naive (unguarded) conflict independence** omitting the `u ≠ x` self-query guard: forbids
`u ∈ querySet π (A (π x))` even when `u = x`. -/
def IsNaiveConflictIndep {N q : ℕ} (A : PermInverter N q) (π : Equiv.Perm (Fin N))
    (I : Finset (Fin N)) : Prop :=
  ∀ x ∈ I, ∀ u ∈ I, u ∉ (A (π x)).querySet π

/-- Decidability of `IsNaiveConflictIndep`. -/
instance instDecidableIsNaiveConflictIndep {N q : ℕ} (A : PermInverter N q)
    (π : Equiv.Perm (Fin N)) (I : Finset (Fin N)) : Decidable (IsNaiveConflictIndep A π I) :=
  inferInstanceAs (Decidable (∀ x ∈ I, ∀ u ∈ I, u ∉ (A (π x)).querySet π))

/-- A `1`-query self-checking inverter on `Fin 4`: on target `y`, it queries the true preimage
`x = witnessPerm4.symm y` to check whether `π x = y` before returning `x`. Every vertex `x` queries
itself (`x ∈ querySet π (selfQueryInv4 (π x))`). -/
def selfQueryInv4 : PermInverter 4 1 :=
  fun y => .query (witnessPerm4.symm y) (fun _ => .done (witnessPerm4.symm y))

/-- **Turán Self-Query Sharpness Witness (`witness_turan_self_query_sharpness4`):**
On `selfQueryInv4` and `witnessPerm4`:
1. Under the **naive** conflict graph (missing `u ≠ x`), EVERY independent set is empty (`I = ∅`)
   because every `x : Fin 4` queries itself;
2. Under the **guarded** conflict graph (`u ≠ x`), ALL `4` vertices form a conflict-independent set
   (`Finset.univ`, `card = 4`), and the self-query-guarded decoder recovers `witnessPerm4.symm y`
   identically for every `y : Fin 4` with zero stored table entries (`Iᶜ = ∅`). -/
theorem witness_turan_self_query_sharpness4 :
    (∀ I : Finset (Fin 4), IsNaiveConflictIndep selfQueryInv4 witnessPerm4 I → I = ∅) ∧
    (IsConflictIndep selfQueryInv4 witnessPerm4 Finset.univ ∧
      (Finset.univ : Finset (Fin 4)).card = 4 ∧
      ∀ y : Fin 4,
        decodeInvFromDesc selfQueryInv4
          (encodePermWithSet (a := 4) witnessPerm4 Finset.univ (by decide)) y =
        witnessPerm4.symm y) := by
  decide

end PNP.GGKT05IncompressiblePermutationCore
