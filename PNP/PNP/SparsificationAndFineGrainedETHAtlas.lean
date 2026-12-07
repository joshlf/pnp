/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.IPZSERFReductionsAndETHSETH

/-!
# Atlas: Sparsification and the Fine-Grained ETH / SETH Framework

This capstone module bundles the results of

* `PNP.IPZSparsificationCore` (flower-branching sparsification algorithm, exact satisfiability
  preservation),
* `PNP.IPZSparsificationLemmaBounds` (quantitative Sparsification Lemma with explicit constants),
* `PNP.IPZSERFReductionsAndETHSETH` (sub-exponential reduction families, width reduction,
  ETH / SETH, and graph reductions built on the published `SimpleGraphSpec`, `HasIndSet`,
  `HasVertexCover`, `IsKColorable`, and `kColorCNF` infrastructure)

into a single statement `SparsificationAtlas` with proof `sparsificationAtlas`, and derives a few
corollaries that combine the pieces.

## What is proved unconditionally

1. **Exact solution-set preservation** of the branching algorithm for every threshold sequence
   and every recursion budget.
2. **The Sparsification Lemma**: for every width `k` and `ε = 1 / d`, at most `2 ^ (n / d)` leaves
   (as `leaves ^ d ≤ 2 ^ n`), each a `k`-CNF over the same variables with at most
   `C(k, d) n + 1` clauses, with explicit (doubly exponential in `k`) thresholds and constants;
   the branching tree has `2 L - 1` nodes whose formulas have `O(|φ| + n)` clauses.
3. **Width reduction**: every `k`-CNF with `m` clauses is equisatisfiable with a `3`-CNF over
   `n + m k + 1` variables with at most `m (k + 1)` clauses.
4. **Combinatorial SERFs**: `k`-SAT `→` `3`-SAT (sparsify then split), `3`-SAT `→` `k`-SAT,
   `3`-SAT `→` linear-clause `3`-SAT, `3`-SAT `→` Independent Set, Independent Set `↔` Vertex
   Cover, Independent Set `↔` Clique, and `k`-Coloring `→` `k`-SAT, each with exact correctness,
   output-count, parameter-growth, and size-growth bounds.
5. **Structural SERF theory** in any time model with the listed closure laws: closure of
   sub-exponential time under efficient SERFs and transitivity of efficient SERFs.

## What is conditional, and on what

The ETH / SETH consequences (`SETH ⇒ ETH`, `ETH ⇔` linear-clause hardness, `¬ ETH ⇒` all `k`-SAT
sub-exponential, ETH lower bounds for Independent Set, Vertex Cover, and Clique, and
`ETH ⇒ P ≠ NP` for any class containing `3`-SAT) are proved in an abstract `TimeModel`, under the
explicit hypothesis that the model implements the named reductions within time
`2 ^ (n / d) poly(size)`. ETH and SETH themselves are, of course, not proved.

## Literature References

- **Russell Impagliazzo, Ramamohan Paturi, and Francis Zane (2001):** *Which Problems Have Strongly
  Exponential Complexity?*, *Journal of Computer and System Sciences* 63(4):512–530,
  `doi:10.1006/jcss.2001.1774`.
- **Russell Impagliazzo and Ramamohan Paturi (2001):** *On the Complexity of k-SAT*, *Journal of
  Computer and System Sciences* 62(2):367–375, `doi:10.1006/jcss.2000.1727`.
- **Chris Calabro, Russell Impagliazzo, and Ramamohan Paturi (2006):** *A Duality between Clause
  Width and Clause Density for SAT*, *CCC 2006*, pp. 252–260.
-/

namespace PNP.SparsificationAndFineGrainedETHAtlas

open Finset PNP.IPZSparsificationCore PNP.IPZSparsificationLemmaBounds
open PNP.IPZSERFReductionsAndETHSETH
open PNP.GraphOrderingPrincipleCore (SimpleGraphSpec)
open PNP.IndependentSetAndVertexCoverCNFCore (HasIndSet HasVertexCover)
open PNP.GraphKColoringCNFCore (IsKColorable kColorCNF)

/-! ## Section 1: Corollaries Combining the Pieces -/

/-- **Sparsify-then-split, unconditionally.** For every `k`-CNF `φ` over `n` variables and every
`d ≥ 1` there is a list of at most `2 ^ (n / d)` `3`-CNF formulas, each over at most
`((C(k, d) + 1) k + 2)(n + 1)` variables, such that `φ` is satisfiable iff one of them is. -/
theorem sparsify_then_split (k d : ℕ) (hd : 1 ≤ d) {n : ℕ} (φ : CNF n) (hφ : IsKCNF k φ) :
    ∃ L : List (Σ N : ℕ, CNF N), L.length ^ d ≤ 2 ^ n ∧
      (∀ y ∈ L, IsKCNF 3 y.2 ∧ y.1 ≤ ((ipzClauseConst k d + 1) * k + 2) * (n + 1)) ∧
      (Satisfiable φ ↔ ∃ y ∈ L, Satisfiable y.2) := by
  refine ⟨((kSATtoThreeSAT k).red d ⟨n, φ, hφ⟩).map (fun y => ⟨y.1, y.2.1⟩), ?_, ?_, ?_⟩
  · rw [List.length_map]
    have h := ipz_sparsify_length k d hd φ hφ
    simpa [kSATtoThreeSAT] using h
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    exact ⟨z.2.2, (kSATtoThreeSAT k).param_le d ⟨n, φ, hφ⟩ z hz⟩
  · rw [show Satisfiable φ = (kSAT k).Yes ⟨n, φ, hφ⟩ from rfl, (kSATtoThreeSAT k).correct d]
    simp only [List.mem_map]
    constructor
    · rintro ⟨z, hz, hsat⟩
      exact ⟨⟨z.1, z.2.1⟩, ⟨z, hz, rfl⟩, hsat⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, hsat⟩
      exact ⟨z, hz, hsat⟩

/-- **Total output size of sparsification.** For `d ≥ 1`, the leaves of `ipzSparsify k d φ`
together contain at most `2 ^ (n / d) (C(k, d) n + 1)` clauses, stated as
`(∑ |ψ|) ^ d ≤ 2 ^ n (C(k, d) n + 1) ^ d`. -/
theorem sparsify_total_size (k d : ℕ) (hd : 1 ≤ d) {n : ℕ} (φ : CNF n) (hφ : IsKCNF k φ) :
    ((ipzSparsify k d φ).map Finset.card).sum ^ d ≤ 2 ^ n * (ipzClauseConst k d * n + 1) ^ d := by
  have hsum : ((ipzSparsify k d φ).map Finset.card).sum ≤
      (ipzSparsify k d φ).length * (ipzClauseConst k d * n + 1) := by
    have := List.sum_le_length_nsmul ((ipzSparsify k d φ).map Finset.card)
      (ipzClauseConst k d * n + 1) (by
        intro x hx
        obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.1 hx
        exact (ipz_sparsify_leaf k d φ hφ ψ hψ).2)
    rwa [List.length_map, smul_eq_mul] at this
  calc ((ipzSparsify k d φ).map Finset.card).sum ^ d
      ≤ ((ipzSparsify k d φ).length * (ipzClauseConst k d * n + 1)) ^ d := Nat.pow_le_pow_left hsum d
    _ = (ipzSparsify k d φ).length ^ d * (ipzClauseConst k d * n + 1) ^ d := mul_pow _ _ _
    _ ≤ 2 ^ n * (ipzClauseConst k d * n + 1) ^ d :=
        Nat.mul_le_mul_right _ (ipz_sparsify_length k d hd φ hφ)

/-- **Unsatisfiability certificates split along sparsification.** `φ` is unsatisfiable iff every
leaf is unsatisfiable. -/
theorem unsat_iff_all_leaves_unsat (k d : ℕ) {n : ℕ} (φ : CNF n) :
    ¬ Satisfiable φ ↔ ∀ ψ ∈ ipzSparsify k d φ, ¬ Satisfiable ψ := by
  rw [ipz_sparsify_sat_iff k d φ]
  push Not
  exact Iff.rfl

/-- **Under ETH all of `3`-SAT, linear-clause `3`-SAT (for some density), Independent Set,
Vertex Cover, and Clique are not sub-exponential** in the model, given efficient
implementations of the named reductions. -/
theorem eth_consequences (M : TimeModel) (h : ETH M)
    (hspars : (sparsifySERF 3).Efficient M) (hIS : threeSATtoIndSet.Efficient M)
    (hVC : indSetToVertexCover.Efficient M) (hCl : indSetToClique.Efficient M) :
    ¬ SubExp M (kSAT 3) ∧ (∃ C, ¬ SubExp M (sparseSAT 3 C)) ∧ ¬ SubExp M indSetProblem ∧
      ¬ SubExp M vertexCoverProblem ∧ ¬ SubExp M cliqueProblem ∧ ¬ InP M (kSAT 3) := by
  refine ⟨h, ?_, not_subExp_indSet_of_eth M hIS h, (not_subExp_vc_clique_of_eth M hIS hVC hCl h).1,
    (not_subExp_vc_clique_of_eth M hIS hVC hCl h).2, not_inP_of_eth M h⟩
  by_contra hall
  push Not at hall
  exact h (subExp_of_serf M _ hspars (fun d => hall _))

/-! ## Section 2: The Atlas -/

/-- **The sparsification / fine-grained complexity atlas.** Each field records one result of the
three underlying modules. -/
structure SparsificationAtlas : Prop where
  -- Exact solution-set preservation for every thresholds and budget.
  holds_iff : ∀ (θ : ℕ → ℕ) (k fuel n : ℕ) (σ : Assignment n) (φ : CNF n),
    cnfHolds σ φ ↔ ∃ ψ ∈ sparsify θ k fuel φ, cnfHolds σ ψ
  -- The Sparsification Lemma with explicit parameters.
  sparsification : ∀ (k d : ℕ), 1 ≤ d → ∀ (n : ℕ) (φ : CNF n), IsKCNF k φ →
    (ipzSparsify k d φ).length ^ d ≤ 2 ^ n ∧
    (∀ ψ ∈ ipzSparsify k d φ, IsKCNF k ψ ∧ ψ.card ≤ ipzClauseConst k d * n + 1) ∧
    (∀ σ : Assignment n, cnfHolds σ φ ↔ ∃ ψ ∈ ipzSparsify k d φ, cnfHolds σ ψ)
  -- Work bound: `2 L - 1` nodes with formulas of `≤ |φ| + T` clauses.
  work : ∀ (k d n : ℕ) (φ : CNF n), IsKCNF k φ →
    (nodeFormulas (ipzThresholds k d) k (ipzFuel k d n) (reduce φ)).length + 1 =
      2 * (ipzSparsify k d φ).length ∧
    ∀ G ∈ nodeFormulas (ipzThresholds k d) k (ipzFuel k d n) (reduce φ),
      IsKCNF k G ∧ G.card ≤ φ.card + tmax (ipzM k d) k n
  -- Width reduction.
  width_reduction : ∀ (k n : ℕ) (φ : CNF n), IsKCNF k φ →
    (Satisfiable φ ↔ Satisfiable (widthReduce k φ)) ∧ IsKCNF 3 (widthReduce k φ) ∧
      (widthReduce k φ).card ≤ φ.card * (k + 1)
  -- Closure of sub-exponential time under efficient SERFs.
  serf_closure : ∀ (M : TimeModel) (A : ParamProblem) (B : ℕ → ParamProblem) (R : SERF A B),
    R.Efficient M → (∀ d, SubExp M (B d)) → SubExp M A
  -- Transitivity of efficient SERFs.
  serf_trans : ∀ (M : TimeModel) (A B C : ParamProblem) (R₁ : SERFTo A B) (R₂ : SERFTo B C),
    R₁.Efficient M → R₂.Efficient M → (R₁.comp R₂).Efficient M
  -- `SETH ⇒ ETH`.
  seth_eth : ∀ M : TimeModel, (∀ k, (kSATtoThreeSAT k).Efficient M) → SETH M → ETH M
  -- ETH via linear-clause `3`-SAT.
  eth_sparse : ∀ M : TimeModel, (∀ C, (sparseEmbed 3 C).Efficient M) →
    (sparsifySERF 3).Efficient M → (ETH M ↔ ∃ C, ¬ SubExp M (sparseSAT 3 C))
  -- `ETH ⇒ P ≠ NP` for any class containing `3`-SAT.
  eth_p_ne_np : ∀ (M : TimeModel), ETH M → ∀ NP : ParamProblem → Prop, NP (kSAT 3) →
    ¬ ∀ A, NP A → InP M A
  -- `k`-Coloring is captured by the published colorability CNF.
  coloring_sat : ∀ (k N : ℕ) (G : SimpleGraphSpec N),
    IsKColorable G k ↔ Satisfiable (convCNF (kColorCNF G k))
  -- Clique / Independent Set duality.
  clique_indSet : ∀ (N s : ℕ) (G : SimpleGraphSpec N),
    HasClique G s ↔ HasIndSet (complGraph G) s
  -- Clause-occurrence graph correctness.
  sat_indSet : ∀ (n : ℕ) (d : Lit n) (ψ : CNF n), IsKCNF 3 ψ → (∀ C ∈ ψ, C.Nonempty) →
    (Satisfiable ψ ↔ HasIndSet (satGraph d (clauseList ψ)) (clauseList ψ).length)

/-- **The atlas holds.** -/
theorem sparsificationAtlas : SparsificationAtlas where
  holds_iff θ k fuel _ σ φ := sparsify_holds_iff θ k fuel σ φ
  sparsification k d hd _ φ hφ := ipz_sparsification_lemma k d hd φ hφ
  work k d _ φ hφ := ipz_work_bound k d φ hφ
  width_reduction _ _ _ hφ :=
    ⟨widthReduce_sat_iff hφ, widthReduce_kcnf _ _, card_widthReduce_le hφ⟩
  serf_closure M _ _ R hR hB := subExp_of_serf M R hR hB
  serf_trans _ _ _ _ R₁ R₂ h₁ h₂ := SERF.comp_efficient R₁ R₂ h₁ h₂
  seth_eth M hR h := eth_of_seth M hR h
  eth_sparse M hemb hspars := eth_iff_sparse M hemb hspars
  eth_p_ne_np M h NP h3 := p_ne_np_of_eth M h NP h3
  coloring_sat k _ G := by
    rw [← PNP.GraphKColoringCNFCore.kColorCNF_sat_iff_properColoring]
    exact exists_congr (fun a => eval_iff_cnfHolds _ a)
  clique_indSet _ s G := hasClique_iff_hasIndSet_compl G s
  sat_indSet _ d _ h3 hne := satisfiable_iff_hasIndSet d h3 hne

end PNP.SparsificationAndFineGrainedETHAtlas
